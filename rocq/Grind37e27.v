Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 122). *)
Lemma NUM69X640 : 100573234 = 2 * 24547214 + 51478806.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
