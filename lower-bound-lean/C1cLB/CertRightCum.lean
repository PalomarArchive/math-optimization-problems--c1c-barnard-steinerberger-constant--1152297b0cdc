module

public import C1cLB.JumpCheck

@[expose] public section

namespace C1cLB

theorem right_cum_ok : checkRightCum = true := by decide +kernel

end C1cLB
