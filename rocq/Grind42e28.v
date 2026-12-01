Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 123). *)
Lemma NUM74X682 : 1026216148 = S 1026216147.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
