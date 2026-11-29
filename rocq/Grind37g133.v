(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69gs. *)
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
               Grind37e126 Grind37e127 Grind37e128 Grind37e129 Grind37e13 Grind37e130 Grind37e132 Grind37e133 Grind37e164 Grind37e175 Grind37e2 Grind37e24 Grind37e35 Grind37m1 Grind37m2 Grind37m3 Grind37g132.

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

Lemma CASCADE69gs : forall w,
  hsteps (HB [2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 10247151613 1 20232815075 ((1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 1574823209 1 3 (repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  (* step 5246: sTUP *)
  apply (hsteps_trans _ (HC [2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 10247151613 20232815074 2 ((1574823208, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X780.
    rewrite NUM69X781.
    apply (sTUP [2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 10247151613 20232815075 1574823210 2 ((1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 5247: hGRIND_even 10116407535 *)
  apply (hsteps_trans _ (HB [2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 10247151612 1 20232815074 ((2, 2) :: (1574823208, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X782.
    rewrite NUM69X783.
    apply (hGRIND_even 10116407535 [2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 10247151612 ((1574823208, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); [exact P69u5247 | exact P69s5247].
  }
  (* step 5248: P TUP2_1 *)
  apply (hsteps_trans _ (HC [10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 20232815074 1 2 ((1574823206, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X784.
    rewrite NUM69X785.
    rewrite NUM69X786.
    apply (sTUP2_1 [2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 10247151612 20232815073 1574823208 ((1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 5249: P TDN *)
  apply (hsteps_trans _ (HB [10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 20232815074 1 4 ((1574823206, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    apply (sTDN [10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 20232815074 ((1574823206, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
  }
  (* step 5250: sTUP *)
  apply (hsteps_trans _ (HC [10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 20232815074 3 2 ((1574823204, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X787.
    apply (sTUP [10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 20232815074 4 1574823206 2 ((1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 5251: CLEANG_even 787411601 *)
  apply (hsteps_trans _ (HB [10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 20232815074 1 1574823208 ((2, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X788.
    rewrite NUM69X789.
    apply (CLEANG_even 787411601 [10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 20232815074 ((1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); exact P69s5251.
  }
  (* step 5252: P TRANS2_1 *)
  rewrite NUM69X790.
  rewrite NUM69X791.
  rewrite NUM69X792.
  apply (sTRANS2_1 [10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 20232815074 1574823207 1 (repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69gt: steps 5253-5253 of the CASCADE69 chain. *)
