Require Import Arith Lia.
Require Import Grind37h.
Lemma P69u3877 : 1 <= 109194183.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
