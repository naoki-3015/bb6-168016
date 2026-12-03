(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78mz. *)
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
               Grind46g227.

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

Lemma CASCADE78mz : forall w,
  hsteps (HB [18431; 1309; 206; 19] 33004 1 51693 (repeat (1, 2) 120384 ++ (42705, 2) :: (1, 1) :: repeat (1, 2) 667423 ++ (995173, 2) :: (1, 1) :: repeat (1, 2) 4168244 ++ (16832096, 2) :: (1, 1) :: repeat (1, 2) 64769829 ++ (216110650, 2) :: (1, 1) :: repeat (1, 2) 488802474 ++ (366381348, 2) :: (1, 1) :: repeat (1, 2) 3001648826 ++ (66454013, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [18431; 1309; 206; 19] 153388 1 292461 ((42705, 2) :: (1, 1) :: repeat (1, 2) 667423 ++ (995173, 2) :: (1, 1) :: repeat (1, 2) 4168244 ++ (16832096, 2) :: (1, 1) :: repeat (1, 2) 64769829 ++ (216110650, 2) :: (1, 1) :: repeat (1, 2) 488802474 ++ (366381348, 2) :: (1, 1) :: repeat (1, 2) 3001648826 ++ (66454013, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 153388 with (33004 + 120384)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 292461 with (51693 + 2 * 120384)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 10007: M pop12 (120384,) *)
  apply (pop12 120384 [18431; 1309; 206; 19] 33004 51693 ((42705, 2) :: (1, 1) :: repeat (1, 2) 667423 ++ (995173, 2) :: (1, 1) :: repeat (1, 2) 4168244 ++ (16832096, 2) :: (1, 1) :: repeat (1, 2) 64769829 ++ (216110650, 2) :: (1, 1) :: repeat (1, 2) 488802474 ++ (366381348, 2) :: (1, 1) :: repeat (1, 2) 3001648826 ++ (66454013, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78na: steps 10008-10013 of the CASCADE78 chain. *)
