Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 263). *)
Lemma NUM76X473 : 128253892 = 128253894 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
