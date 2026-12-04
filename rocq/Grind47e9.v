Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 17). *)
Lemma NUM79X1 : 10106216237376 = S 10106216237375.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
