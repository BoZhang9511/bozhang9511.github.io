-- A concrete two-stack interpreter. Each stack is a positive Nat with a
-- leading binary sentinel 1 and its least significant bit at the top.
-- The Python machine format is shifted by one in every field.
-- State 1 starts, state 0 accepts. Top 0 means empty, 1 and 2 mean bits.
-- Action 0 pops, 1 leaves the stack unchanged, 2 and 3 push bits 0 and 1.
namespace LeanBridgeMachine

structure Rule where
  state : Nat
  left : Nat
  right : Nat
  nextState : Nat
  leftAction : Nat
  rightAction : Nat

def top (stack : Nat) : Nat :=
  if stack == 1 then 0 else stack % 2 + 1

def applyAction (stack action : Nat) : Nat :=
  match action with
  | 0 => stack / 2
  | 1 => stack
  | 2 => stack * 2
  | _ => stack * 2 + 1

def lookup (state left right : Nat) : List Rule → Option Rule
  | [] => none
  | r :: rs =>
    if r.state == state && r.left == left && r.right == right then
      some r
    else
      lookup state left right rs

-- Time is exact. An accepting state cannot be padded with extra steps.
def run (program : List Rule) (state left right : Nat) : Nat → Bool
  | 0 => state == 0
  | steps + 1 =>
    if state == 0 then false else
    match lookup state (top left) (top right) program with
    | none => false
    | some r =>
      run program r.nextState (applyAction left r.leftAction)
        (applyAction right r.rightAction) steps

def accepts (program : List Rule) (x y t : Nat) : Bool :=
  x != 0 && y != 0 && run program 1 x y t

end LeanBridgeMachine
