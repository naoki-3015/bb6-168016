Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 188). *)
Lemma NUM74X316 : 160223668 = S 160223667.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
