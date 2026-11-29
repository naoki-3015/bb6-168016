Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 183). *)
Lemma NUM69X259 : 41106488 = 2 * 20553242 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
