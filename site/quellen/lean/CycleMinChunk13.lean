import Collatz.CycleMinDefs

/-! Satz 151, Block 13: Abstieg für alle Zahlen in `[851968, 917504)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk13_0 : dscChk 851968 4096 = true := by decide +kernel
theorem dk13_1 : dscChk 856064 4096 = true := by decide +kernel
theorem dk13_2 : dscChk 860160 4096 = true := by decide +kernel
theorem dk13_3 : dscChk 864256 4096 = true := by decide +kernel
theorem dk13_4 : dscChk 868352 4096 = true := by decide +kernel
theorem dk13_5 : dscChk 872448 4096 = true := by decide +kernel
theorem dk13_6 : dscChk 876544 4096 = true := by decide +kernel
theorem dk13_7 : dscChk 880640 4096 = true := by decide +kernel
theorem dk13_8 : dscChk 884736 4096 = true := by decide +kernel
theorem dk13_9 : dscChk 888832 4096 = true := by decide +kernel
theorem dk13_10 : dscChk 892928 4096 = true := by decide +kernel
theorem dk13_11 : dscChk 897024 4096 = true := by decide +kernel
theorem dk13_12 : dscChk 901120 4096 = true := by decide +kernel
theorem dk13_13 : dscChk 905216 4096 = true := by decide +kernel
theorem dk13_14 : dscChk 909312 4096 = true := by decide +kernel
theorem dk13_15 : dscChk 913408 4096 = true := by decide +kernel

theorem dkc13_0 : dscChk 851968 4096 = true := dk13_0
theorem dkc13_1 : dscChk 851968 8192 = true :=
  dscChk_append (a := 851968) 4096 4096 dkc13_0 dk13_1
theorem dkc13_2 : dscChk 851968 12288 = true :=
  dscChk_append (a := 851968) 8192 4096 dkc13_1 dk13_2
theorem dkc13_3 : dscChk 851968 16384 = true :=
  dscChk_append (a := 851968) 12288 4096 dkc13_2 dk13_3
theorem dkc13_4 : dscChk 851968 20480 = true :=
  dscChk_append (a := 851968) 16384 4096 dkc13_3 dk13_4
theorem dkc13_5 : dscChk 851968 24576 = true :=
  dscChk_append (a := 851968) 20480 4096 dkc13_4 dk13_5
theorem dkc13_6 : dscChk 851968 28672 = true :=
  dscChk_append (a := 851968) 24576 4096 dkc13_5 dk13_6
theorem dkc13_7 : dscChk 851968 32768 = true :=
  dscChk_append (a := 851968) 28672 4096 dkc13_6 dk13_7
theorem dkc13_8 : dscChk 851968 36864 = true :=
  dscChk_append (a := 851968) 32768 4096 dkc13_7 dk13_8
theorem dkc13_9 : dscChk 851968 40960 = true :=
  dscChk_append (a := 851968) 36864 4096 dkc13_8 dk13_9
theorem dkc13_10 : dscChk 851968 45056 = true :=
  dscChk_append (a := 851968) 40960 4096 dkc13_9 dk13_10
theorem dkc13_11 : dscChk 851968 49152 = true :=
  dscChk_append (a := 851968) 45056 4096 dkc13_10 dk13_11
theorem dkc13_12 : dscChk 851968 53248 = true :=
  dscChk_append (a := 851968) 49152 4096 dkc13_11 dk13_12
theorem dkc13_13 : dscChk 851968 57344 = true :=
  dscChk_append (a := 851968) 53248 4096 dkc13_12 dk13_13
theorem dkc13_14 : dscChk 851968 61440 = true :=
  dscChk_append (a := 851968) 57344 4096 dkc13_13 dk13_14
theorem dkc13_15 : dscChk 851968 65536 = true :=
  dscChk_append (a := 851968) 61440 4096 dkc13_14 dk13_15

/-- Block 13 vollständig. -/
theorem dkBlock13 : dscChk 851968 65536 = true := dkc13_15

end Collatz
