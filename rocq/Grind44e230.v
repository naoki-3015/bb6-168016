Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 305). *)
Lemma NUM76X722 : 87464520 = 87464522 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
