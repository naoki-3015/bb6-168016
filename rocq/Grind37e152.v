Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 69). *)
Lemma NUM69X757 : 436776744 = 2 * 218388370 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
