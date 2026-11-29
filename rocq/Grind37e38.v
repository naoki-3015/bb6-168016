Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 132). *)
Lemma NUM69X414 : 82212980 = 2 * 41106488 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
