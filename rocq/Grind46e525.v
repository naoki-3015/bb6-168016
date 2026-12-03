Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 488). *)
Lemma NUM78X3480 : 893407603 = 2 * 87838668 + 717730267.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
