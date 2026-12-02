Require Import Arith Lia.
Require Import Grind45h.
Lemma P77s16 : 58293340382 <= 59610922994.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
