Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 49). *)
Lemma NUM64X385 : 56957933 = 56957932 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
