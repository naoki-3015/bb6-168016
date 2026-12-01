Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 231). *)
Lemma NUM74X972 : 70308106 = 2 * 35154049 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
