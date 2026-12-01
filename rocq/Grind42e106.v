Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 194). *)
Lemma NUM74X573 : 141986628 = S 141986627.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
