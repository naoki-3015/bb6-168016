Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 147). *)
Lemma NUM74X102 : 490281678 = 2 * 245140837 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
