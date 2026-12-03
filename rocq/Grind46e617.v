Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 570). *)
Lemma NUM78X4667 : 642947091 = 642947093 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
