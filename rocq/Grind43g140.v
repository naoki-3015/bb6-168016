(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75id. *)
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
               Grind43g139.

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

Lemma CASCADE75id : forall w,
  hsteps (HB [34934; 6252; 1155; 766; 113; 33; 19; 0] 51846 1 95001 (repeat (1, 2) 364206 ++ (266842, 2) :: (1, 1) :: repeat (1, 2) 2598104 ++ (132643085, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [34934; 6252; 1155; 766; 113; 33; 19; 0] 416052 1 823413 ((266842, 2) :: (1, 1) :: repeat (1, 2) 2598104 ++ (132643085, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 416052 with (51846 + 364206)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 823413 with (95001 + 2 * 364206)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 6961: M pop12 (364206,) *)
  apply (pop12 364206 [34934; 6252; 1155; 766; 113; 33; 19; 0] 51846 95001 ((266842, 2) :: (1, 1) :: repeat (1, 2) 2598104 ++ (132643085, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75ie: steps 6962-6968 of the CASCADE75 chain. *)
