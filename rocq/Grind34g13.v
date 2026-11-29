(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66aa. *)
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
               Grind34g12.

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

Lemma CASCADE66aa : forall w,
  hsteps (HB [34471; 17336; 1228; 116; 14; 5] 13385 1 3 (repeat (1, 2) 93638 ++ (978625, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [34471; 17336; 1228; 116; 14; 5] 107023 1 187279 ((978625, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  replace 107023 with (13385 + 93638)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 187279 with (3 + 2 * 93638)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 950: M pop12 (93638,) *)
  apply (pop12 93638 [34471; 17336; 1228; 116; 14; 5] 13385 3 ((978625, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
Qed.

(* CASCADE66ab: steps 951-1006 of the CASCADE66 chain. *)
