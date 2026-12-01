(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75st. *)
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
               Grind43g310.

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

Lemma CASCADE75st : forall w,
  hsteps (HB [25981; 15902; 2264; 859; 458; 49; 5] 3605 1 3 (repeat (1, 2) 92392 ++ (127109, 2) :: (1, 1) :: repeat (1, 2) 687531 ++ (2299983, 2) :: (1, 1) :: repeat (1, 2) 5052224 ++ (86341247, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [25981; 15902; 2264; 859; 458; 49; 5] 95997 1 184787 ((127109, 2) :: (1, 1) :: repeat (1, 2) 687531 ++ (2299983, 2) :: (1, 1) :: repeat (1, 2) 5052224 ++ (86341247, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 95997 with (3605 + 92392)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 184787 with (3 + 2 * 92392)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 14652: M pop12 (92392,) *)
  apply (pop12 92392 [25981; 15902; 2264; 859; 458; 49; 5] 3605 3 ((127109, 2) :: (1, 1) :: repeat (1, 2) 687531 ++ (2299983, 2) :: (1, 1) :: repeat (1, 2) 5052224 ++ (86341247, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75su: steps 14653-14658 of the CASCADE75 chain. *)
