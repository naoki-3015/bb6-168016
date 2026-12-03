Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 931). *)
Lemma NUM78X1725 : 80498265 = S (S 80498263).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
