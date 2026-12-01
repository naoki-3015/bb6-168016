Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 167). *)
Lemma NUM74X103 : 249067409 = S 249067408.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
