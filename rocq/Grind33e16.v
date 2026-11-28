Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 5). *)
Lemma NUM65X10 : 1043013386 = 1043013388 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
