Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 151). *)
Lemma NUM69X133 : 63496942 = 63496944 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
