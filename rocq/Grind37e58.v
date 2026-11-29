Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 150). *)
Lemma NUM69X128 : 63496944 = 63496946 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
