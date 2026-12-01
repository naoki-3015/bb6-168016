Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 205). *)
Lemma NUM74X657 : 93611618 = S 93611617.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
