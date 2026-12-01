Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 255). *)
Lemma NUM74X181 : 55522236 = 55522237 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
