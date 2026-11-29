Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 153). *)
Lemma NUM69X135 : 63496940 = 2 * 9320378 + 44856184.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
