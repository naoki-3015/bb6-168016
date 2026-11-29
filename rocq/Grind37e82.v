Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 172). *)
Lemma NUM69X480 : 46027031 = 46027033 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
