Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 525). *)
Lemma NUM78X811 : 759743200 = 759743202 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
