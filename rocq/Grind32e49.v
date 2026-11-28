Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 53). *)
Lemma NUM64X381 : 56957925 = 56957927 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
