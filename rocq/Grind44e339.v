Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 99). *)
Lemma NUM76X16 : 10183002225 = 2 * 1891086267 + 6400829691.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
