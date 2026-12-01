Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 204). *)
Lemma NUM74X270 : 111044478 = S 111044477.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
