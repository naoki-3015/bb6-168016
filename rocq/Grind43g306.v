(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75sg. *)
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
               Grind43g305.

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

Lemma CASCADE75sg : forall w,
  hsteps (HB [45214; 5045; 462; 151; 83; 33; 19; 0] 81522 1 45925 (repeat (1, 2) 320803 ++ (1148938, 2) :: (1, 1) :: repeat (1, 2) 2526110 ++ (96445697, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [45214; 5045; 462; 151; 83; 33; 19; 0] 402325 1 687531 ((1148938, 2) :: (1, 1) :: repeat (1, 2) 2526110 ++ (96445697, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 402325 with (81522 + 320803)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 687531 with (45925 + 2 * 320803)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 14122: M pop12 (320803,) *)
  apply (pop12 320803 [45214; 5045; 462; 151; 83; 33; 19; 0] 81522 45925 ((1148938, 2) :: (1, 1) :: repeat (1, 2) 2526110 ++ (96445697, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75sh: steps 14123-14129 of the CASCADE75 chain. *)
