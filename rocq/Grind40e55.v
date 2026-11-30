Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 148). *)
Lemma NUM72X1280 : 416140760 = 416140761 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
