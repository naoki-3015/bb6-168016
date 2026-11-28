Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 47). *)
Lemma NUM64X108 : 59922982 = 59922984 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
