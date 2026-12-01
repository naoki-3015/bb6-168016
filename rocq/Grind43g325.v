(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75ts. *)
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
               Grind43g324.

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

Lemma CASCADE75ts : forall w,
  hsteps (HB [25807; 13127; 3711; 2204; 317; 40; 14; 5] 36217 1 3 (repeat (1, 2) 145198 ++ (452891, 2) :: (1, 1) :: repeat (1, 2) 1788674 ++ (1232408, 2) :: (1, 1) :: repeat (1, 2) 12404434 ++ (61532377, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [25807; 13127; 3711; 2204; 317; 40; 14; 5] 181415 1 290399 ((452891, 2) :: (1, 1) :: repeat (1, 2) 1788674 ++ (1232408, 2) :: (1, 1) :: repeat (1, 2) 12404434 ++ (61532377, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 181415 with (36217 + 145198)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 290399 with (3 + 2 * 145198)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 15457: M pop12 (145198,) *)
  apply (pop12 145198 [25807; 13127; 3711; 2204; 317; 40; 14; 5] 36217 3 ((452891, 2) :: (1, 1) :: repeat (1, 2) 1788674 ++ (1232408, 2) :: (1, 1) :: repeat (1, 2) 12404434 ++ (61532377, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75tt: steps 15458-15463 of the CASCADE75 chain. *)
