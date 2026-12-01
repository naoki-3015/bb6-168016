(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74b. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind42.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE74b : forall w,
  hsteps (HB [17481; 12514; 2964; 523; 265; 14; 5] 104511 1 174241 (repeat (1, 2) 1060669 ++ (6350322, 2) :: (1, 1) :: repeat (1, 2) 13880557 ++ (3926572, 2) :: (1, 1) :: repeat (1, 2) 245140838 ++ (2516681388, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [17481; 12514; 2964; 523; 265; 14; 5] 1165180 1 2295579 ((6350322, 2) :: (1, 1) :: repeat (1, 2) 13880557 ++ (3926572, 2) :: (1, 1) :: repeat (1, 2) 245140838 ++ (2516681388, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 1165180 with (104511 + 1060669)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 2295579 with (174241 + 2 * 1060669)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 29: M pop12 (1060669,) *)
  apply (pop12 1060669 [17481; 12514; 2964; 523; 265; 14; 5] 104511 174241 ((6350322, 2) :: (1, 1) :: repeat (1, 2) 13880557 ++ (3926572, 2) :: (1, 1) :: repeat (1, 2) 245140838 ++ (2516681388, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74c: steps 30-85 of the CASCADE74 chain. *)
