(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75fx. *)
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
               Grind43g104.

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

Lemma CASCADE75fx : forall w,
  hsteps (HB [63760; 9101; 1016; 211; 123; 35; 20; 0] 104994 1 167533 (repeat (1, 2) 671570 ++ (1809380, 2) :: (1, 1) :: repeat (1, 2) 7154081 ++ (10078199, 2) :: (1, 1) :: repeat (1, 2) 41904324 ++ (203080049, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [63760; 9101; 1016; 211; 123; 35; 20; 0] 776564 1 1510673 ((1809380, 2) :: (1, 1) :: repeat (1, 2) 7154081 ++ (10078199, 2) :: (1, 1) :: repeat (1, 2) 41904324 ++ (203080049, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 776564 with (104994 + 671570)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1510673 with (167533 + 2 * 671570)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 5267: M pop12 (671570,) *)
  apply (pop12 671570 [63760; 9101; 1016; 211; 123; 35; 20; 0] 104994 167533 ((1809380, 2) :: (1, 1) :: repeat (1, 2) 7154081 ++ (10078199, 2) :: (1, 1) :: repeat (1, 2) 41904324 ++ (203080049, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75fy: steps 5268-5274 of the CASCADE75 chain. *)
