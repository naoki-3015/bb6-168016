Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 110). *)
Lemma NUM69X775 : 130744072 = 2 * 65372035 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
