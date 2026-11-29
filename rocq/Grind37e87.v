Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 177). *)
Lemma NUM69X210 : 44856178 = 2 * 18640762 + 7574654.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
