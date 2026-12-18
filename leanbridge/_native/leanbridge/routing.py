"""Packed Beneš switching and bit dilation with a fixed equation template.

A caller must impose inclusion.inclusions(c, pairs, width) on the accumulated
pairs. Every pair asserts bitwise submask inclusion. Neither the number of
lanes N nor their bit width d is compiled into the equations. For N = 2^s
the largest inclusion operand has O(N d s²) bits. The encoder computes
switch settings by alternating colors on cycles, using O(N s) record visits.

Lane zero is at the low end. The destination of input lane i is destination[i].
"""
from .power import power


def _repeat(x, bits, count):
    """Repeat a short bit block, avoiding division by a long repunit."""
    y = 0
    for bit in bin(count)[2:]:
        used = y.bit_length()
        # Pad to a full number of blocks, even if x starts with zeros.
        w = ((used + bits - 1) // bits) * bits
        y |= y << w
        if bit == '1':
            y = (y << bits) | x
    return y


def _pack(words, bits):
    """Little-endian concatenation by a balanced tree."""
    values = list(words)
    while len(values) > 1:
        values = [x | (y << bits) for x, y in zip(values[::2], values[1::2])] + (
            values[-1:] if len(values) % 2 else [])
        bits *= 2
    return values[0]


def _switches(destination, d):
    n = len(destination)
    if n < 2 or n & (n-1) or sorted(destination) != list(range(n)):
        raise ValueError("a permutation on at least two power-of-two lanes is required")
    s = n.bit_length()-1
    # A byte per lane avoids quadratic copying of immutable giant integers.
    left, right = [[bytearray(n) for _ in range(s)] for _ in range(2)]

    def visit(perm, j, offset):
        if len(perm) == 1:
            return
        rev = [0]*len(perm)
        for i, target in enumerate(perm):
            rev[target] = i
        # Each edge is an item. Its two neighbors are the items sharing
        # its pair at the input and output. Every cycle has even length.
        colors = [None]*len(perm)
        for start in range(len(perm)):
            if colors[start] is not None:
                continue
            colors[start] = 0
            stack = [start]
            while stack:
                i = stack.pop()
                for k in (i ^ 1, rev[perm[i] ^ 1]):
                    if colors[k] is None:
                        colors[k] = 1 - colors[i]
                        stack.append(k)
                    elif colors[k] == colors[i]:
                        raise ArithmeticError("inconsistent permutation coloring")
        half = len(perm)//2
        children = [[0]*half, [0]*half]
        for i in range(0, len(perm), 2):
            index = offset + (i << j)
            left[j][index] = colors[i]
            right[j][index] = colors[rev[i]]
        for i, target in enumerate(perm):
            children[colors[i]][i//2] = target//2
        visit(children[0], j+1, offset)
        visit(children[1], j+1, offset+(1 << j))

    visit(destination, 0, 0)
    return tuple([_pack(row, d) for row in side] for side in (left, right))


class Routing:
    """Shared variable-geometry routing for any fixed number of columns."""

    @staticmethod
    def capacity(s, d):
        """Bit width required by the emitted inclusion operands."""
        if min(s, d) < 1:
            raise ValueError("need s,d >= 1")
        return 2*(1 + d*(1 << s))*s*(s+2)

    def __init__(self, c, pairs, s, d):
        self.c, self.pairs = c, pairs
        c.le(1, s)
        c.le(1, d)
        self.width = self._s = self._n = self._d = self._bits = None
        if c.encoding:
            self._s, self._d = c.small(s), c.small(d)
            self.width = self.capacity(self._s, self._d)
            self._n = 1 << self._s
            self._bits = 2*(1 + self._d*self._n)
            c.size = max(c.size, 16*max(64, self.width)**2)
        self.N = power(c, 2, s, self._s)
        self.C = power(c, 2, d, self._d)
        self.limit = power(c, self.C, self.N, self._n)
        self.Nbits = power(c, 2, self.N, self._n)
        self.ones = c.nat(_repeat(1, self._d, self._n) if c.encoding else None)
        c.eq((self.C-1)*self.ones, self.limit-1)

        # Store the s switching stages as digits < H in radix D = H².
        # The extra bit permits the last squared stride L² = C^N.
        H = 2*self.limit
        self._D = D = H*H
        self._Ds = Ds = power(c, D, s, self._s)
        V = power(c, Ds, s, self._s)
        self._full = V*Ds*Ds-1

        def geometric(step, end, offset):
            host = None
            if c.encoding:
                j = 1 if offset is None else self._s+offset
                host = _repeat(1, self._bits*j, self._s)
            r = c.nat(host)
            c.eq(r*(step-1), end-1)
            return r

        self._R = R = geometric(D, Ds, None)
        self._Rs = geometric(Ds, V, 0)
        self._Rs1 = geometric(Ds*D, V*Ds, 1)
        self._Rs2 = geometric(Ds*D*D, V*Ds*Ds, 2)
        self._rows = (H-1)*R
        self._records = (self.limit-1)*R
        self._middle = (D-1)*self._Rs1
        self._diagonal = (D-1)*self._Rs2
        self._spreads = {}

        self._L, self._L2 = self._strides(self.C, self.limit, self._d)
        self._dilate_mask = self._switch_mask = None

    def _column(self, values, mask=None):
        x = self.c.nat(_pack(values, self._bits) if self.c.encoding else None)
        self.pairs.append((x, self._rows if mask is None else mask))
        return x

    def _extract(self, x, mask, space, out=None):
        # The two summands occupy disjoint bit sets. Thus the equation
        # x = out + (x-out) is carry-free and forces out = x AND mask.
        if out is None:
            out = self.c.nat(self.c.small(x) & self.c.small(mask) if self.c.encoding else None)
        self.pairs.extend(((out, mask), (x-out, space-mask)))
        return out

    def _product(self, x, y, z):
        """Require rowwise x_i*y_i=z_i. Each operand is bounded by construction."""
        # For j >= s+1, X*R_(j-1) gives s disjoint copies of s digits.
        # Keeping indices ji picks digit i from copy i. Products in the
        # second extraction have unique indices i+(s+1)k and fit in D.
        if y not in self._spreads:
            self._spreads[y] = self._extract(y*self._Rs, self._middle, self._full)
        diagonal = self._extract(z*self._Rs1, self._diagonal, self._full)
        self._extract(x*self._spreads[y], self._diagonal, self._full, diagonal)

    def _link(self, old, new, first, last):
        self.c.eq(self._D*new + first, old + self._Ds*last)

    def _strides(self, first, last, width):
        values, squares = [], []
        if self.c.encoding:
            values = [1 << (width << i) for i in range(self._s)]
            squares = [x*x for x in values]
        x, y = self._column(values), self._column(squares)
        self._product(x, x, y)
        self._link(x, y, first, last)
        return x, y


    def _dilation_init(self):
        if self._dilate_mask is not None:
            return
        self._U, _ = self._strides(2, self.Nbits, 1)
        anchors, masks = [], []
        if self.c.encoding:
            for j in range(self._s):
                k = 1 << j
                anchors.append(_repeat(1, 2*k*self._d, self._n//(2*k)))
                masks.append(anchors[-1]*((1 << k)-1))
        t = self._column(anchors)
        m = self._column(masks)
        self._product(t, self._L2-self._R, self._records)
        self._product(t, self._U-self._R, m)
        self._dilate_mask = m
        self._dilate_masks = masks

    def dilate(self, x):
        """Spread an N-bit word into the low bits of N base-C lanes."""
        self._dilation_init()
        c = self.c
        c.le(0, x)
        c.lt(x, self.Nbits)
        lo, hi, narrow, wide = [], [], [], []
        word = None
        if c.encoding:
            word = c.small(x)
            if not 0 <= word < 1 << self._n:
                raise ValueError("word outside the chosen dilation width")
            for j in reversed(range(self._s)):
                k = 1 << j
                a = word & self._dilate_masks[j]
                b = (word >> k) & self._dilate_masks[j]
                lo.append(a)
                hi.append(b)
                narrow.append(b << k)
                wide.append(b << (k*self._d))
                word = a + wide[-1]
        # Stages run in descending order, so linking them backwards
        # lets both strides be generated in ascending order by squaring.
        a = self._column(reversed(lo), self._dilate_mask)
        b = self._column(reversed(hi), self._dilate_mask)
        old = self._column(reversed(narrow))
        new = self._column(reversed(wide))
        self._product(b, self._U, old)
        self._product(b, self._L, new)
        result = c.nat(word)
        self.pairs.append((result, self.ones))
        self._link(a+new, a+old, result, x)
        return result

    def _permutation_init(self):
        if self._switch_mask is not None:
            return
        halves, switches = [], []
        if self.c.encoding:
            for j in range(self._s):
                k = 1 << j
                stride = 2*k*self._d
                count = self._n//(2*k)
                halves.append(_repeat((1 << (k*self._d))-1, stride, count))
                switches.append(_repeat(_repeat(1, self._d, k), stride, count))
        low = self._column(halves)
        self._product(low, self._L+self._R, self._records)
        self._switch_mask = self._column(switches)
        self.c.eq((self.C-1)*self._switch_mask, low)

    def _sweep(self, x, switches):
        c = self.c
        before, after, masks, left, right = [], [], [], [], []
        word = None
        if c.encoding:
            word = c.small(x)
            if not 0 <= word < 1 << (self._n*self._d):
                raise ValueError("column exceeds chosen lane width")
            for j, selector in enumerate(switches):
                shift = self._d << j
                before.append(word)
                mask = (selector << self._d) - selector
                masks.append(mask << shift)
                a = word & mask
                b = word & masks[-1]
                left.append(a << shift)
                right.append(b >> shift)
                word = word - a - b + left[-1] + right[-1]
                after.append(word)
        c.le(0, x)
        c.lt(x, self.limit)
        old = self._column(before, self._records)
        new = self._column(after, self._records)
        low = (self.C-1)*self._column(switches, self._switch_mask)
        high = self._column(masks, self._records)
        self._product(low, self._L, high)
        a = self._extract(old, low, self._records)
        b = self._extract(old, high, self._records)
        moved_a = self._column(left, self._records)
        moved_b = self._column(right, self._records)
        self._product(a, self._L, moved_a)
        self._product(moved_b, self._L, b)
        c.eq(old + moved_a + moved_b, new + a + b)
        middle = c.nat(word)
        c.lt(middle, self.limit)
        self._link(old, new, x, middle)
        return middle

    def permute(self, source, target, destination=None):
        """Constrain two words to represent permutations of the same lanes."""
        self._permutation_init()
        left = right = None
        if self.c.encoding:
            if destination is None or len(destination) != self._n:
                raise ValueError("one target index per source lane is required")
            left, right = _switches(destination, self._d)
        self.c.eq(self._sweep(source, left), self._sweep(target, right))

