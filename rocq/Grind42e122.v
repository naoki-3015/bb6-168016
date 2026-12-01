Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 208). *)
Lemma NUM74X651 : 93611616 = S 93611615.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
