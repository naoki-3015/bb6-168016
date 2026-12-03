(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78ty. *)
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
               Grind46g352.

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

Lemma CASCADE78ty : forall w,
  hsteps (HB [28531; 18223; 2063; 1229; 231; 147; 20; 0] 34113 1 3 (repeat (1, 2) 144174 ++ (308491, 2) :: (1, 1) :: repeat (1, 2) 1518520 ++ (26402600, 2) :: (1, 1) :: repeat (1, 2) 60832970 ++ (65244876, 2) :: (1, 1) :: repeat (1, 2) 406977647 ++ (2436745305, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [28531; 18223; 2063; 1229; 231; 147; 20; 0] 178287 1 288351 ((308491, 2) :: (1, 1) :: repeat (1, 2) 1518520 ++ (26402600, 2) :: (1, 1) :: repeat (1, 2) 60832970 ++ (65244876, 2) :: (1, 1) :: repeat (1, 2) 406977647 ++ (2436745305, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 178287 with (34113 + 144174)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 288351 with (3 + 2 * 144174)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 14419: M pop12 (144174,) *)
  apply (pop12 144174 [28531; 18223; 2063; 1229; 231; 147; 20; 0] 34113 3 ((308491, 2) :: (1, 1) :: repeat (1, 2) 1518520 ++ (26402600, 2) :: (1, 1) :: repeat (1, 2) 60832970 ++ (65244876, 2) :: (1, 1) :: repeat (1, 2) 406977647 ++ (2436745305, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78tz: steps 14420-14425 of the CASCADE78 chain. *)
