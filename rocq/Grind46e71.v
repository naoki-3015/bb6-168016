Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1061). *)
Lemma NUM78X3689 : 48945606 = 2 * 24472802 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
