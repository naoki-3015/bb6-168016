(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75ua. *)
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
               Grind43g332.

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

Lemma CASCADE75ua : forall w,
  hsteps (HB [3711; 2204; 317; 40; 14; 5] 13127 1 25809 (repeat (1, 2) 181415 ++ (1716242, 2) :: (1, 1) :: repeat (1, 2) 4030241 ++ (5576357, 2) :: (1, 1) :: repeat (1, 2) 24808872 ++ (11914631, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [3711; 2204; 317; 40; 14; 5] 194542 1 388639 ((1716242, 2) :: (1, 1) :: repeat (1, 2) 4030241 ++ (5576357, 2) :: (1, 1) :: repeat (1, 2) 24808872 ++ (11914631, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 194542 with (13127 + 181415)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 388639 with (25809 + 2 * 181415)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 15494: M pop12 (181415,) *)
  apply (pop12 181415 [3711; 2204; 317; 40; 14; 5] 13127 25809 ((1716242, 2) :: (1, 1) :: repeat (1, 2) 4030241 ++ (5576357, 2) :: (1, 1) :: repeat (1, 2) 24808872 ++ (11914631, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75ub: steps 15495-15550 of the CASCADE75 chain. *)
