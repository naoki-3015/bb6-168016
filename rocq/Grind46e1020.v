Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 933). *)
Lemma NUM78X1723 : 80498264 = 2 * 40249129 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
