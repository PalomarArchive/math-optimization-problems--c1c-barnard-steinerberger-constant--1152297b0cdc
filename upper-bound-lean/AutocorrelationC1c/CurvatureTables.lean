module

public import AutocorrelationC1c.Pass2Table
public import AutocorrelationC1c.CurvatureTablesA
public import AutocorrelationC1c.CurvatureTablesB


@[expose] public section

namespace AutocorrelationC1c

def phiBoundOf (idx : Nat) : Nat → Int :=
  match idx with
  | 0 => phiBound_0
  | 1 => phiBound_1
  | 2 => phiBound_2
  | 3 => phiBound_3
  | 4 => phiBound_4
  | 5 => phiBound_5
  | _ => phiBound_6

end AutocorrelationC1c
