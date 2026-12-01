(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75dr. *)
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
               Grind43g73.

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

Lemma CASCADE75dr : forall w,
  hsteps (HB [96065; 13385; 1535; 819; 243; 150; 20; 0] 164402 1 228250 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 529016 ++ (3335943, 2) :: (1, 1) :: repeat (1, 2) 10094394 ++ (328793021, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [96065; 13385; 1535; 819; 243; 150; 20; 0] 164403 1 228252 ((1, 1) :: repeat (1, 2) 529016 ++ (3335943, 2) :: (1, 1) :: repeat (1, 2) 10094394 ++ (328793021, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 164403 with (164402 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 228252 with (228250 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3390: M pop12 (1,) *)
  apply (pop12 1 [96065; 13385; 1535; 819; 243; 150; 20; 0] 164402 228250 ((1, 1) :: repeat (1, 2) 529016 ++ (3335943, 2) :: (1, 1) :: repeat (1, 2) 10094394 ++ (328793021, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75ds: steps 3391-3391 of the CASCADE75 chain. *)
