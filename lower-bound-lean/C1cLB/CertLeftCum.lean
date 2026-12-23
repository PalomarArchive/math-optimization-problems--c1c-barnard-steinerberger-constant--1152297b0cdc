module

public import C1cLB.JumpCheck

@[expose] public section

namespace C1cLB

theorem left_cum_ok : checkLeftCum = true := by decide +kernel

end C1cLB
