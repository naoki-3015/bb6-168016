Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 935). *)
Lemma NUM78X1720 : 80498262 = 80498264 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
