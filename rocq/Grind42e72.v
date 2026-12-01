Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 163). *)
Lemma NUM74X774 : 300352431 = 300352433 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
