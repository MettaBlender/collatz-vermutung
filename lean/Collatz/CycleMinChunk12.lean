import Collatz.CycleMinDefs

/-! Satz 151, Block 12: Abstieg für alle Zahlen in `[786432, 851968)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk12_0 : dscChk 786432 4096 = true := by decide +kernel
theorem dk12_1 : dscChk 790528 4096 = true := by decide +kernel
theorem dk12_2 : dscChk 794624 4096 = true := by decide +kernel
theorem dk12_3 : dscChk 798720 4096 = true := by decide +kernel
theorem dk12_4 : dscChk 802816 4096 = true := by decide +kernel
theorem dk12_5 : dscChk 806912 4096 = true := by decide +kernel
theorem dk12_6 : dscChk 811008 4096 = true := by decide +kernel
theorem dk12_7 : dscChk 815104 4096 = true := by decide +kernel
theorem dk12_8 : dscChk 819200 4096 = true := by decide +kernel
theorem dk12_9 : dscChk 823296 4096 = true := by decide +kernel
theorem dk12_10 : dscChk 827392 4096 = true := by decide +kernel
theorem dk12_11 : dscChk 831488 4096 = true := by decide +kernel
theorem dk12_12 : dscChk 835584 4096 = true := by decide +kernel
theorem dk12_13 : dscChk 839680 4096 = true := by decide +kernel
theorem dk12_14 : dscChk 843776 4096 = true := by decide +kernel
theorem dk12_15 : dscChk 847872 4096 = true := by decide +kernel

theorem dkc12_0 : dscChk 786432 4096 = true := dk12_0
theorem dkc12_1 : dscChk 786432 8192 = true :=
  dscChk_append (a := 786432) 4096 4096 dkc12_0 dk12_1
theorem dkc12_2 : dscChk 786432 12288 = true :=
  dscChk_append (a := 786432) 8192 4096 dkc12_1 dk12_2
theorem dkc12_3 : dscChk 786432 16384 = true :=
  dscChk_append (a := 786432) 12288 4096 dkc12_2 dk12_3
theorem dkc12_4 : dscChk 786432 20480 = true :=
  dscChk_append (a := 786432) 16384 4096 dkc12_3 dk12_4
theorem dkc12_5 : dscChk 786432 24576 = true :=
  dscChk_append (a := 786432) 20480 4096 dkc12_4 dk12_5
theorem dkc12_6 : dscChk 786432 28672 = true :=
  dscChk_append (a := 786432) 24576 4096 dkc12_5 dk12_6
theorem dkc12_7 : dscChk 786432 32768 = true :=
  dscChk_append (a := 786432) 28672 4096 dkc12_6 dk12_7
theorem dkc12_8 : dscChk 786432 36864 = true :=
  dscChk_append (a := 786432) 32768 4096 dkc12_7 dk12_8
theorem dkc12_9 : dscChk 786432 40960 = true :=
  dscChk_append (a := 786432) 36864 4096 dkc12_8 dk12_9
theorem dkc12_10 : dscChk 786432 45056 = true :=
  dscChk_append (a := 786432) 40960 4096 dkc12_9 dk12_10
theorem dkc12_11 : dscChk 786432 49152 = true :=
  dscChk_append (a := 786432) 45056 4096 dkc12_10 dk12_11
theorem dkc12_12 : dscChk 786432 53248 = true :=
  dscChk_append (a := 786432) 49152 4096 dkc12_11 dk12_12
theorem dkc12_13 : dscChk 786432 57344 = true :=
  dscChk_append (a := 786432) 53248 4096 dkc12_12 dk12_13
theorem dkc12_14 : dscChk 786432 61440 = true :=
  dscChk_append (a := 786432) 57344 4096 dkc12_13 dk12_14
theorem dkc12_15 : dscChk 786432 65536 = true :=
  dscChk_append (a := 786432) 61440 4096 dkc12_14 dk12_15

/-- Block 12 vollständig. -/
theorem dkBlock12 : dscChk 786432 65536 = true := dkc12_15

end Collatz
