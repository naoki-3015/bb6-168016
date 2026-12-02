Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 319). *)
Lemma NUM76X390 : 51407488 = 2 * 8425920 + 34555648.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
