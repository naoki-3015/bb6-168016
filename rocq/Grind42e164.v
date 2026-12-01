Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 246). *)
Lemma NUM74X784 : 61834209 = 61834211 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
