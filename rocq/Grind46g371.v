(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78vb. *)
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
               Grind46g370.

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

Lemma CASCADE78vb : forall w,
  hsteps (HB [137045; 27136; 4025; 491; 259; 93; 50; 14; 5] 188208 1 228115 (repeat (1, 2) 770219 ++ (2485171, 2) :: (1, 1) :: repeat (1, 2) 6691072 ++ (6329384, 2) :: (1, 1) :: repeat (1, 2) 60832970 ++ (65244876, 2) :: (1, 1) :: repeat (1, 2) 406977647 ++ (2436745305, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [137045; 27136; 4025; 491; 259; 93; 50; 14; 5] 958427 1 1768553 ((2485171, 2) :: (1, 1) :: repeat (1, 2) 6691072 ++ (6329384, 2) :: (1, 1) :: repeat (1, 2) 60832970 ++ (65244876, 2) :: (1, 1) :: repeat (1, 2) 406977647 ++ (2436745305, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 958427 with (188208 + 770219)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1768553 with (228115 + 2 * 770219)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 15277: M pop12 (770219,) *)
  apply (pop12 770219 [137045; 27136; 4025; 491; 259; 93; 50; 14; 5] 188208 228115 ((2485171, 2) :: (1, 1) :: repeat (1, 2) 6691072 ++ (6329384, 2) :: (1, 1) :: repeat (1, 2) 60832970 ++ (65244876, 2) :: (1, 1) :: repeat (1, 2) 406977647 ++ (2436745305, 2) :: (1, 1) :: repeat (1, 2) 4946737120 ++ (3575676448, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78vc: steps 15278-15283 of the CASCADE78 chain. *)
