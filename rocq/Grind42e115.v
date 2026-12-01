Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 201). *)
Lemma NUM74X276 : 111044480 = S 111044479.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
